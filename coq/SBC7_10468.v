(* SBC7_10468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10468_00 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RG_0LE---_1RB1LF_0LE0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10468_01 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RG_0RE---_1RB1LF_0LE0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10468_02 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RA_1RE0LB_0LF---_0RC1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10468_03 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RA_1RE1LG_1LF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10468_04 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RA_1RE1LG_1RF---_0LF0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10468_05 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RA_1RE1LG_1RF---_0LG0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10468_06 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RA_1RE1LG_1RF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10468_07 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB---_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10468_08 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB---_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10468_09 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB---_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10468_10 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB---_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB---_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10468_11 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10468_12 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LG_0LE1RE_1LG1LF_0LB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0RG_0RE1LE_1RG1RF_0RB---_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10468_13 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10468_14 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
