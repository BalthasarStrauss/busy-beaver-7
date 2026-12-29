(* SBC7_1893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_1893_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_1LG0LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_1RG0RE_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_1893_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RF_0LE0LG_1RB1LC_0LA1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE0RG_1LB1RC_0RA1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1893_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RF_0LE0LG_1RB1LC_1LA0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE0RG_1LB1RC_1RA0LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1893_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RF_0LE0LG_1RB1LC_1LA1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE0RG_1LB1RC_1RA1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1893_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RF_0LE0LG_1RB1LC_1LE1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE0RG_1LB1RC_1RE1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1893_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE---_1LB0LB_1RG0RB_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1893_06 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LG_1RB1LC_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RG_1LB1RC_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_1893_07 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LG_1RB1LC_0RC0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RG_1LB1RC_0LC0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1893_08 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LG_1RB1LC_0RE0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RG_1LB1RC_0LE0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1893_09 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LG_1RB1LC_0RE0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RG_1LB1RC_0LE0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110010 d1a=11001 *)
Lemma sbc7_1893_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0RA_0LF0LF_1RG1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1893_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0RA_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1893_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0RA_0LF0RD_1RG1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1893_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0RA_1RD0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1893_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0RA_1RD0LF_1RG1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.
