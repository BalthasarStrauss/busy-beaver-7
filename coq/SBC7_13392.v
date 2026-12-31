(* SBC7_13392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13392_00 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA1RG_1RF0LC_1RD1RF_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_01 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_0RE0LF_1LF1RG_0LG0RA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_02 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_1RE0RB_0RC1LG_0LD0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_03 : ~halts (TM_from_str "1RB0LC_0LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_04 : ~halts (TM_from_str "1RB0LC_0LC---_1RD0LC_1RE1RF_0LF1LG_0RG1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13392_05 : ~halts (TM_from_str "1RB0LC_0LC---_1RE0RD_1RC1RA_1LF0LF_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_06 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LC0LE_0RF1LG_1RA1RC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13392_07 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13392_08 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13392_09 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_10 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LC0LG_0RF1LG_1RA1RC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_11 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LE0RG_1RF0LB_1LA1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LE1RD_0RE0LG_1LF0RB_1RA1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_12 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LE0RG_1RF0LB_1LA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LE1RD_0RE0LG_1LF0RB_1RA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_13 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LE1LG_1RF0LB_1LA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LE1RD_0RE1RG_1LF0RB_1RA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13392_14 : ~halts (TM_from_str "1RB0LC_0LC---_1RE1LD_0LE1RF_1RF0LB_1LA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LE1RD_0RE1LF_1LF0RB_1RA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
