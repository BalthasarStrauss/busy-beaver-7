(* SBC7_1172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1172_00 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RD1LA_0RF1RE_1LA---_1RG0RD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1172_01 : ~halts (TM_from_str "1RB0LB_0LC0LE_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1172_02 : ~halts (TM_from_str "1RB0LB_0LC0LE_0RF1RD_1LB0RG_1LD0LA_1RD---_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_0LF1LD_1RB0LG_1RD0RA_1LD---_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101010 d1=101000 d1a=1 *)
Lemma sbc7_1172_03 : ~halts (TM_from_str "1RB0LB_0LC0LE_1LF0RD_1LE---_1RF1LB_0LD0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1RF0LD_1RE---_1LF1RB_0RD0LG_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_1172_04 : ~halts (TM_from_str "1RB0LB_0LC0LE_1LG1LD_1RC0RE_1RA1RF_0RD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1RG1RD_1LC0LE_1LA1LF_0LD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1172_05 : ~halts (TM_from_str "1RB0LB_0LC0LE_1RF1LD_1LE1RF_0RF1RG_0RD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1LF1RD_1RE1LF_0LF1LG_0LD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1172_06 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LA1LD_1LE---_1LB1LB_0RG1RF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RA1RD_1RE---_1RB1RB_0LG1LF_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1172_07 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LA1LD_1LE---_1RB1LB_0RG1RF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RA1RD_1RE---_1LB1RB_0LG1LF_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1172_08 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LD0RD_1RE0LB_1RC0RD_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RD0LD_1LE0RB_1LC0LD_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1172_09 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LE0RD_1RC1RD_0LG1LF_1LB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RE0LD_1LC1LD_0RG1RF_1RB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1172_10 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LE0RD_1RC1RD_0LG1LF_1LB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RE0LD_1LC1LD_0RG1RF_1RB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_1172_11 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LF0RD_1RE---_1RF1RA_1RC0RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RF0LD_1LE---_1LF1LA_1LC0LG_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1172_12 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1172_13 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1172_14 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
