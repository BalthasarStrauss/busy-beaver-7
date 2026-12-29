(* SBC7_4471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LA_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4471_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RF_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LF_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RF_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LF_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB0RF_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB0LF_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB1LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB1RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4471_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB1LE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB1RE_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4471_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1LE0LC_1LA---_0RA1RG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_1RE0RC_1RA---_0LA1LG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4471_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1LE1RA_1LB0RB_1RA1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4471_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---0RE_0RB1RA_1RG1RC_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4471_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---1LE_0RB0LC_1RB0RA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1LD_---1RE_0LB0RC_1LB0LA_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4471_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---1LE_0RB0LC_1RB0RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1LD_---1RE_0LB0RC_1LB0LA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4471_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---1LE_0RB0LC_1RB0RF_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1LD_---1RE_0LB0RC_1LB0LF_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
