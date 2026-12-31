(* SBC7_12155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12155_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0RA_0RG1RE_1LF1LE_1RC0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12155_01 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD1LG_0RE1RE_1LF0RA_1RE0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF0LG_1RG1LE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_03 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF0LG_1RG1LE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF0LG_1RG1LE_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF1RB_1RG1LE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_06 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF1RB_1RG1LE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_07 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_0LE0RG_0LF1RB_1RG1LE_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12155_08 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD0LD_1LE1RF_0LF---_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_09 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD1LB_1LE1RC_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_0LD1RB_1RE1LC_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_10 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_0RF1RE_1RF0LG_1LE0RA_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12155_11 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_0RF1RE_1RF0LG_1LE0RA_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12155_12 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1LE0LD_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12155_13 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1LE0LD_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12155_14 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1RE1RD_0LA1RA_1LF0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
