(* SBC7_13488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0RG_0RE0LF_1LF1RG_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0LG_0LE0RF_1RF1LG_1RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0RG_1RE0LB_1LD0RF_0RC1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0LG_1LE0RB_1RD0LF_0LC1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13488_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0RG_1RE0LB_1LD0RF_1RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0LG_1LE0RB_1RD0LF_1LC1LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13488_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_0RC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_0LC1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE0RF_1LF1RD_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE0LF_1RF1LD_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13488_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE0RG_1LF1RD_0LB0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE0LG_1RF1LD_0RB0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13488_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE0RG_1LF1RD_0LB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE0LG_1RF1LD_0RB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE0RG_1LF1RD_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE0LG_1RF1LD_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13488_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1LA_0RE1RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD1RA_0LE1LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_0RB0LG_1LA1RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_0LB0RG_1RA1LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LE_0LA1RF_0LG0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RE_0RA1LF_0RG0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_12 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LF_0LC1RE_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RF_0RC1LE_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LF_0LC1RE_0LG1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RF_0RC1LE_0RG1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13488_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LF_0LC1RE_0LG1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RF_0RC1LE_0RG1LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
