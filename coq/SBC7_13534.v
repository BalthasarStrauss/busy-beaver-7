(* SBC7_13534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_13534_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LE---_0LF1LF_1LA0RC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RE---_0RF1RF_1RA0LC_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_13534_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LE---_0LF1LF_1LA0RC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RE---_0RF1RF_1RA0LC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RF1RD_1LE0RE_0RB1LC_0RG0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_09 : ~halts (TM_from_str "1RB0LC_1LC1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_10 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LD1LB_0RE1LG_1LF0RE_1RF0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RD1RB_0LE1RG_1RF0LE_1LF0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_11 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LD1LB_1RE1LG_0RB0LF_---0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RD1RB_1LE1RG_0LB0RF_---0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_12 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_13 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13534_14 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
