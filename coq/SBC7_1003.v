(* SBC7_1003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1003_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LB_1RE0LF_1LF0RA_1LD0LF_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1003_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LB_1RE1LB_0RF0RA_1LG0RD_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1003_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LB_1RE1RE_0RF0RA_1LG0RD_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1003_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1003_04 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1003_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1003_06 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1003_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1003_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_0LE0RA_0RA1LC_0RG1RE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1003_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_0LE0RA_1LG1LC_0RG1LF_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1003_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_0LE0RA_1LG1LC_0RG1RE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1003_11 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_1RE0LC_1LC0RA_1RE0LG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1003_12 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1RE0LF_1LD0RA_1LD0LF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1003_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1RE0LF_1LD0RA_1LD0LF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1003_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1RE0LF_1LF0RA_1LD0LF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
