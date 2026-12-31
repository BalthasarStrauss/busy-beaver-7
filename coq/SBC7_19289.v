(* SBC7_19289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19289_00 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RF1LD_1RA0LC_---1LC_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19289_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_0RA1LD_0LE---_1LB0LB_1RG1LB_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_0LA1RD_0RE---_1RB0RB_1LG1RB_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19289_02 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1LD_1LE---_0LF0LB_0RA1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1RE1RD_1RE---_0RF0RB_0LA1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19289_03 : ~halts (TM_from_str "1RB1LA_0LC0RG_0RD0RC_1LE1RA_0LF---_0LG0LE_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0LD0LC_1RE1LA_0RF---_0RG0RE_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19289_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE0RD_1RC1LD_---1LF_1LG1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RE0LD_1LC1RD_---1RF_1RG1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19289_05 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF0LD_0RE---_1LC0RA_1RB0LB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RF0RD_0LE---_1RC0LA_1LB0RB_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19289_06 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LG1LD_1LE---_0LF0LB_0RA0RF_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RG1RD_1RE---_0RF0RB_0LA0LF_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19289_07 : ~halts (TM_from_str "1RB1LA_0LC1LD_0RF1RD_0RE0LA_1LA1RC_1RG0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19289_08 : ~halts (TM_from_str "1RB1LA_0LC1LE_1RA1RD_1LB0RA_1LF0RC_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1RE_1LA1LD_1RB0LA_1RF0LC_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19289_09 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19289_10 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19289_11 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19289_12 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_---0RF_1RD1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19289_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19289_14 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RG0LF_0RG1RF_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
