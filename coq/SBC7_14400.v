(* SBC7_14400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14400_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE0RC_1RC0LC_1RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14400_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE1RB_1RF1RE_1RA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1LE0RE_0RB0LE_1RD---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1LE0RE_0RB0LG_1RD---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1RE---_0LE1LA_0LC1LD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_1LE---_0RE1RA_0RC1RD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1RE---_0LE1LA_0LC1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_1LE---_0RE1RA_0RC1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0RD_0RB0LE_1LA0RD_1RE---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14400_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0RD_0RB0LE_1LA1LG_1RE---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14400_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RB1RD_1RA0RE_1LF1RA_0LA---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RC0LD_0RE1LF_1LA0RB_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LC0RD_0LE1RF_1RA0LB_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14400_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RD0LB_---0LE_1LF0LC_0RA0LA_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LD0RB_---0RE_1RF0RC_0LA0RA_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14400_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RD0LB_0LE0LC_1LF---_0RA0LA_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LD0RB_0RE0RC_1RF---_0LA0RA_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14400_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RD0LD_0RB0LE_1LA0LG_1RE---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14400_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RD0LD_0RB0LE_1LA0RD_1RE---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14400_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RD0LD_0RE1LF_1LA0LC_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LD0RD_0LE1RF_1RA0RC_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
