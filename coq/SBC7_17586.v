(* SBC7_17586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17586_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_1LA0LB_1LA1RG_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_1RA0RB_1RA1LG_0LC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_01 : ~halts (TM_from_str "1RB0LB_1RC0LF_0LD0LA_1LB0RE_1RD1LC_1LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RF_0RD0RA_1RB0LE_1LD1RC_1RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_02 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD1RB_---0LE_1LA1LF_1RB0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD1LB_---0RE_1RA1RF_1LB0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17586_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1LC_1LA1LD_1RB0RF_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1RC_1RA1RD_1LB0LF_1LB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17586_04 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RG_1LA0LE_0LD0LF_0RG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LG_1RA0RE_0RD0RF_0LG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17586_05 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD0LE_0LE0LF_1LC0RF_0RG1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD0RE_0RE0RF_1RC0LF_0LG1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LA_1RF1LA_1LE0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RA_1LF1RA_1RE0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_07 : ~halts (TM_from_str "1RB0LC_0LA1LC_1RA0RD_1RE0LG_1RF---_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RC_1LA0LD_1LE0RG_1LF---_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_08 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LG_1LA0LB_1LA0RF_1RE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RG_1RA0RB_1RA0LF_1LE0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_09 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_1LB0RF_1RD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_1RB0LF_1LD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17586_10 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LF_1RE---_1LB1RD_0LG0RE_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1LD1RF_1LE---_1RB1LD_0RG0LE_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17586_11 : ~halts (TM_from_str "1RB0LC_0LA1RG_0LD1LF_1RE---_0RB0LE_1LE0LD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LG_0RD1RF_1LE---_0LB0RE_1RE0RD_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17586_12 : ~halts (TM_from_str "1RB0LC_0LC---_0LD0RB_1LE1LF_1LF1LA_1RG1RA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_0RD0LB_1RE1RF_1RF1RA_1LG1LA_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17586_13 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RF1LD_1LE0LF_0RA1RG_1RE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LF1RD_1RE0RF_0LA1LG_1LE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17586_14 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LE1RB_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RE1LB_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
