(* SBC7_13774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13774_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_0RC1LA_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13774_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_1LF0LE_0RB---_0LG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13774_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_1RC0RG_---1RE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_1LC0LG_---1LE_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13774_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_1RC0RG_---1RE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_1LC0LG_---1LE_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13774_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE1LG_0LB1RE_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE1RG_0RB1LE_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [0;1;0] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13774_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_1LE0RA_0RF1LG_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_1RE0LA_0LF1RG_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13774_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_1LE0RF_0RF1LG_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_1RE0LF_0LF1RG_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13774_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_0RF1LE_1LA0RD_1RA1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13774_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_0RF1LE_1LA0RD_1RA1RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13774_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LB_1LE1LA_1LA0LG_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RB_1RE1RA_1RA0RG_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_13774_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LE_0LC1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_13774_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_1RD0LE_1RC1LA_1LG0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [0] [0] [1;0;1] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13774_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD---_1LE0RA_1RG0LF_0RG1LA_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13774_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LA_1LE0RG_0RD1RB_1LG1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13774_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LB_1LE1LB_0LA1LE_0RG---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0RB_1RE1RB_0RA1RE_0LG---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
