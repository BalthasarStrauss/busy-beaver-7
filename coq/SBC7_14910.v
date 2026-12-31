(* SBC7_14910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14910_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG1LD_1RE0LF_0LA1RC_0RC1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14910_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LE0LD_1LA1LD_0LC0RF_---1RG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_1RE0RD_1RA1RD_0RC0LF_---1LG_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14910_02 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RE1LD_0RB0LG_1RB1LF_---0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_1LE1RD_0LB0RG_1LB1RF_---0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14910_03 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=- *)
Lemma sbc7_14910_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LF0RD_1RB1RE_1LF0RF_1LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RF0LD_1LB1LE_1RF0LF_1RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [0;1;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14910_05 : ~halts (TM_from_str "1RB0RE_1LC0RC_0RF0LD_1LE---_1RF1LG_0LD0RA_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14910_06 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0RD_1LA1RE_0LC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0LD_1RA1LE_0RC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14910_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LF0RD_1LA1RE_0LC0LB_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RF0LD_1RA1LE_0RC0RB_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14910_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LF_0LC---_1LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14910_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LF_0LC---_1LG1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14910_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC1LF_0LC---_1LG0RA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14910_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC1LF_0LC---_1LG0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_14910_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0LB0LF_1LA0LF_1LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0RB0RF_1RA0RF_1RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_14910_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0LB0LG_1LA1LF_0RD---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0RB0RG_1RA1RF_0LD---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14910_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RG1LD_1RE1RB_0RA0LF_---0LD_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
