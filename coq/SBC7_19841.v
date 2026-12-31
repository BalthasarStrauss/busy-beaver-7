(* SBC7_19841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19841_00 : ~halts (TM_from_str "1RB1LF_0LB1LC_0RC1RD_1RE0RG_1LA0LC_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19841_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0LF_1LA0RE_1RD1LE_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0RD0RF_1RA0LE_1LD1RE_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19841_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LD_1LE0RF_0LA1RB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RD_1RE0LF_0RA1LB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19841_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LD_1LE0RF_0LA1RC_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RD_1RE0LF_0RA1LC_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA0RG_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA0LG_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA1RC_0LC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA1LC_0RC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA1RC_1LE0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA1LC_1RE0RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_07 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LB_1LC0RC_1LG0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RB_1RC0LC_1RG0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19841_08 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LE_1LC0RF_1LG0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RE_1RC0LF_1RG0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_09 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RC_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LC_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_10 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RC_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LC_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_11 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RC_0LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LC_0RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_12 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RC_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LC_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19841_13 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RC_1LC0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LC_1RC0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19841_14 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RF_1LG1RD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LF_1RG1LD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
