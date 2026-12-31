(* SBC7_19896.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19896) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19896_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LG1LD_1LE---_0RF0LB_0LD1LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RG1RD_1RE---_0LF0RB_0RD1RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19896_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LG1LD_1LE---_1RA0LB_0LD1RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RG1RD_1RE---_1LA0RB_0RD1LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19896_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RA0LD_1RE---_1LA0LA_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LA0RD_1LE---_1RA0RA_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19896_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RA1LD_0RE---_0LA1LC_0LE1LA_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LA1RD_0LE---_0RA1RC_0RE1RA_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19896_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RA1LD_0RE---_1LB1LC_0LE1LA_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LA1RD_0LE---_1RB1RC_0RE1RA_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19896_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RB1LD_1LE1LB_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LB1RD_1RE1RB_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19896_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_0LE0RF_---1LC_1RB0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19896_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_0LE0RF_---1LC_1RB0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19896_08 : ~halts (TM_from_str "1RB1LF_1LC1LA_0LD0LC_1RE0LB_0RF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0RD0RC_1LE0RB_0LF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19896_09 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RG_1LA0LA_1RD---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE0RD_0RC0LG_1RA0RA_1LD---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19896_10 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE0LD_0RB---_1LB0RC_0LE0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE0RD_0LB---_1RB0LC_0RE0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19896_11 : ~halts (TM_from_str "1RB1LF_1LC1LC_1LE0RD_---1RC_1LA1RE_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RC_1RE0LD_---1LC_1RA1LE_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19896_12 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD1LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD1RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19896_13 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LF0LG_1RD0LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RF0RG_1LD0RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19896_14 : ~halts (TM_from_str "1RB1LF_1LC1LD_0LD1LA_0RA1RE_1LB0RD_1LG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_0RD1RA_0LA1LE_1RB0LD_1RG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.
