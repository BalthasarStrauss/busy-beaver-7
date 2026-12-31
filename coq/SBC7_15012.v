(* SBC7_15012.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15012) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_00 : ~halts (TM_from_str "1RB0RF_1LB1LC_0RD0LG_0RD1LE_1RA---_1LG1RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0LD0RG_0LD1RE_1LA---_1RG1LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15012_01 : ~halts (TM_from_str "1RB0RF_1LB1LC_0RD1LE_1RG0LE_0LF---_1RC0LA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0LD1RE_1LG0RE_0RF---_1LC0RA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15012_02 : ~halts (TM_from_str "1RB0RF_1LB1LC_0RD1LG_1RE0LE_0LF1RE_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0LD1RG_1LE0RE_0RF1LE_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_03 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE0RF_0RA---_1LG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE0LF_0LA---_1RG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_04 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE0RF_0RD---_1LG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE0LF_0LD---_1RG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_05 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE0RF_0RD---_1LG1RA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE0LF_0LD---_1RG1LA_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_06 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE1LE_0RA---_1LG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE1RE_0LA---_1RG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_07 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE1LE_0RA---_1LG1RA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE1RE_0LA---_1RG1LA_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_08 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0LG_1LE1RC_0RA---_1LG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0RG_1RE1LC_0LA---_1RG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15012_09 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LG_1LE1RA_0RD0LC_1RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RG_1RE1LA_0LD0RC_1LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_10 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_0RB1RA_1LD0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_0LB1LA_1RD0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_0RB1RA_1LD0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_0LB1LA_1RD0LG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_0RG1RA_1LD0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_0LG1LA_1RD0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_13 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_1RD1RA_1LD0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_1LD1LA_1RD0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15012_14 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_1RD1RA_1LD0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_1LD1LA_1RD0LG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
