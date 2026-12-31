(* SBC7_11129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_11129_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1LG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_11129_01 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_11129_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11129_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RB0LD_1LE1RG_1LF0RF_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_11129_04 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RC0LD_1LE0RG_1LF---_1RA1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11129_05 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RE1RB_0LE---_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11129_06 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RF1RB_0LE0RA_1LF---_1RA0LG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_11129_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RG0LD_1LE0RG_1LF---_1RA1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_11129_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RG1RB_1RE1LF_0LF---_1LG0LD_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11129_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LF0LD_0RE0RG_0LF1RE_1RE1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11129_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_---0LD_1RE1LG_1RF1RA_0LE1RF_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11129_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_---0LD_1RE1LG_1RF1RA_1RB1RF_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_11129_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1LD_0LE0LE_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_---1RD_0RE0RE_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_11129_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1LD_0LE0RC_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_---1RD_0RE0LC_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_11129_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1LD_1LA0LE_1LG1RF_0LF0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_---1RD_1RA0RE_1RG1LF_0RF0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.
