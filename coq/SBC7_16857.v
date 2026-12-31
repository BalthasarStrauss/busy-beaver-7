(* SBC7_16857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16857_00 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RA_1RE0RA_1RC0LF_---0LG_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16857_01 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA0LC_1RG1LE_0LF---_1LC0RC_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16857_02 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RE0RD_0LD1LB_1RG1RF_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16857_03 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RF1LA_1RC1LE_1LB1RG_1RE1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_16857_04 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LD0LC_0RE1LB_1RF0RG_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_0RD0RC_0LE1RB_1LF0LG_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16857_05 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LF0RA_1LB0LG_1LD0RA_0RC---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1RF0LA_1RB0RG_1RD0LA_0LC---_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_16857_06 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD1LB_1RG0LB_1LF0RD_0RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD1RB_1LG0RB_1RF0LD_0LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C E [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_16857_07 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD1LB_1RG0LB_1LF0RD_1RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD1RB_1LG0RB_1RF0LD_1LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C E [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16857_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RF0RA_0RE0RC_0LF---_1LG1LC_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LF0LA_0LE0LC_0RF---_1RG1RC_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16857_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_---1LD_0LE1LG_1RA0LF_1RB0RE_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_---1RD_0RE1RG_1LA0RF_1LB0LE_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16857_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_---1LD_0LE1LG_1RA0LF_1RB0RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_---1RD_0RE1RG_1LA0RF_1LB0LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16857_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_---1LD_0LE1LG_1RA1RG_1RB0RE_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_---1RD_0RE1RG_1LA1LG_1LB0LE_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16857_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LD0LB_0RE1RG_1RA0RC_0RA1RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16857_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0RA_1LE1RB_1LB1LD_0LG0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA0LA_1RE1LB_1RB1RD_0RG0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16857_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
