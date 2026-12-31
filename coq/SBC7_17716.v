(* SBC7_17716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_0RA1LF_0LA1LB_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_0LA1RF_0RA1RB_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RA1LF_0LA1LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LA1RF_0RA1RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RA1LF_0LA1LB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LA1RF_0RA1RB_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RA1LF_0LA1LB_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LA1RF_0RA1RB_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RG_1RA1LF_0LA1LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LG_1LA1RF_0RA1RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LF_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_06 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RF_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LF_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_07 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_1RF1LF_0RG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_1LF1RF_0LG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_08 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RD_0LE1RB_1LF1LC_0RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LD_0RE1LB_1RF1RC_0LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RD_0LE1RB_1LF1LC_1RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LD_0RE1LB_1RF1RC_1LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17716_10 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD0RF_0LE1RB_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD0LF_0RE1LB_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17716_11 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_1RF0LF_1LG0RA_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_1LF0RF_1RG0LA_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17716_12 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RE_1LE---_1RB0LF_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LE_1RE---_1LB0RF_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17716_13 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LG_1LE0LE_0RF0LC_0LB1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RG_1RE0RE_0LF0RC_0RB1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17716_14 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LG_1LE0LE_0RF0LC_0LB1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RG_1RE0RE_0LF0RC_0RB1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
