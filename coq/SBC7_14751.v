(* SBC7_14751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LC_0RA1LF_1LG1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LC_0RA1LF_1LG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_02 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LG_0RA1LF_1LE1LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LE_0LE0LC_0RA1LF_1LG1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LE_0LE0LC_0RA1LF_1LG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_05 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LE_0LE0LG_0RA1LF_0RD1LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_06 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LE_0LE0LG_0RA1LF_1RF1LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14751_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LF_1LE---_0RB1LF_0LA0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1RF_1RE---_0LB1RF_0RA0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14751_08 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LG_0LE---_0RA1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1RG_0RE---_0LA1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LG_0LE0LC_0RA1LF_0RD1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LG_0LE0LC_0RA1LF_1LE1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14751_11 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LG_0LE0LC_0RA1LF_1RF1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14751_12 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD1LF_0LE0LF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD1RF_0RE0RF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14751_13 : ~halts (TM_from_str "1RB0RD_0RC1RC_1RD0RB_1RE1LF_1LD1RG_1LA0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14751_14 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD---_1LE0RF_1RG0RF_1LG0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_0RD---_1RE0LF_1LG0LF_1RG0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
