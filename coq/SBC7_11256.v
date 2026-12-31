(* SBC7_11256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_00 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0RE_1RE1LG_1RF---_1LA0RB_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_01 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_02 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11256_03 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_0RE0LF_1RF1RB_1RG1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11256_04 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_0RE0LF_1RF1RB_1RG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_05 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_1RE---_1LF0RB_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_06 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_1RE---_1LF0RB_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11256_07 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_1RE0LG_1LF0RB_1RC0LF_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11256_08 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LD1RE_0LE1RB_0RF1LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11256_09 : ~halts (TM_from_str "1RB1RD_0RC0LA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11256_10 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD0LA_0LE0RA_1LF0RE_1LG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RB_0RD0RA_0RE0LA_1RF0LE_1RG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11256_11 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD0LB_1LE0RG_1RF1LC_1RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_11256_12 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RA_1LE0RG_1LF1RB_1LB0RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11256_13 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RF_0LE0LG_1RB1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11256_14 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RF_0LE1RA_1RB0LB_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
