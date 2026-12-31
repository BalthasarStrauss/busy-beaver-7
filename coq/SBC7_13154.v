(* SBC7_13154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LC_1RE1RF_0RF0RD_0RB0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13154_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RB1LE_1LF0LD_0LB1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LB1RE_1RF0RD_0RB1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13154_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RF_1RF0RC_0RA0LF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13154_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RF_1RF0RC_0RA0LF_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RB0LD_1RF1RD_0RA0RE_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_0LC0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13154_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RG1LE_1RF0LC_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13154_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0LE1LA_0RF0LC_1LA0RD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_0RE1RA_0LF0RC_1RA0LD_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RC0LD_1RE0LD_0LF0RA_1RA1LD_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13154_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE0RA_1RF1LF_0RB1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1RE0LC_0LF0RA_1RA1LD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1RE0LD_0LF0RA_1RA1LD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13154_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0RD_---1LE_1LF0RA_0RG1RB_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13154_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0RD_0RG1LE_0LF0RA_1LC1RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13154_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE0RF_0LB0RA_1LA0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
