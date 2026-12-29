(* SBC7_6940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0RG_1LG1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0LG_1RG1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6940_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RA1LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LA1RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RD0LE_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LD0RE_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RD1LE_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LD1RE_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RD1LE_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LD1RE_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6940_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RD1LF_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LD1RF_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RE1LF_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LE1RF_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6940_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RE1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LE1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6940_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_1LF1LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_1RF1RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_0RA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_0LA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_1RB0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_1LB0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_11 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1RF_0RA0LC_---0RG_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1LF_0LA0RC_---0LG_1RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6940_12 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1RF_1RB0LC_---0RG_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1LF_1LB0RC_---0LG_1RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6940_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1LE---_1LF0LD_0RA0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1RE---_1RF0RD_0LA0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6940_14 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LD_0RA0LC_0LF0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RD_0LA0RC_0RF0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
