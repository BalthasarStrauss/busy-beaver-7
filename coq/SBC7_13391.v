(* SBC7_13391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13391_00 : ~halts (TM_from_str "1RB0LC_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_01 : ~halts (TM_from_str "1RB0LC_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_02 : ~halts (TM_from_str "1RB0LC_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_03 : ~halts (TM_from_str "1RB0LC_0LC---_0RE0LD_1LE0RC_1LF0LE_1RG1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_0LE0RD_1RE0LC_1RF0RE_1LG1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13391_04 : ~halts (TM_from_str "1RB0LC_0LC---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_05 : ~halts (TM_from_str "1RB0LC_0LC---_0RF1LD_1RE1RA_0RG1LA_0LD0RE_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_06 : ~halts (TM_from_str "1RB0LC_0LC---_0RF1LD_1RE1RA_0RG1LA_0LD0RE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_07 : ~halts (TM_from_str "1RB0LC_0LC---_0RF1RD_0RE0RB_0LF1RC_1LG0RD_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13391_08 : ~halts (TM_from_str "1RB0LC_0LC---_0RG1LD_0LE0LC_1RF1RB_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13391_09 : ~halts (TM_from_str "1RB0LC_0LC---_0RG1LD_0LE0LC_1RF1RB_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13391_10 : ~halts (TM_from_str "1RB0LC_0LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13391_11 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0RB_0LE0LA_1LF0RG_0RE1LC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1RD0LB_0RE0RA_1RF0LG_0LE1RC_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13391_12 : ~halts (TM_from_str "1RB0LC_0LC---_1LE0LD_0RC0LE_1LF1LA_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1RE0RD_0LC0RE_1RF1RA_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13391_13 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA0RE_0RF0LG_1RD1RF_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13391_14 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA0RF_1RD1RG_1RE1LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.
