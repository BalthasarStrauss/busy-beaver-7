(* SBC7_20112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20112_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LG_1RE0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RG_1LE0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=111 *)
Lemma sbc7_20112_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_0RE0LB_1LB1RG_1LC1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20112_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LE0RA_1LA0LG_1LF1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF0RD_1RE0LA_1RA0RG_1RF1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20112_03 : ~halts (TM_from_str "1RB1RC_1LC0RC_0LE0LD_0RE0LG_1RF1LB_0RB1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LC_0RE0RD_0LE0RG_1LF1RB_0LB1RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_04 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RF_0LF0LC_1RA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_05 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RF_0LF0LF_1RA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_06 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RF_0LF1LA_1RA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_07 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RG_0LE1LF_0LB1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_08 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RG_0LF0LC_0LB1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_09 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RG_0LF0LF_0LB1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_10 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0LC_1RE1RG_0LF1LA_0LB1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_11 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RE1LD_0LB1RG_1RG1RF_1RA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20112_12 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RF0LD_1LE1RD_0LB0RC_1RD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20112_13 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1LG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20112_14 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RC0LD_1LE0RG_1LF---_1RA1LC_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
