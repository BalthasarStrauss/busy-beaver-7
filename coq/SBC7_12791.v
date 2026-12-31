(* SBC7_12791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12791_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LB_0RG0LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LD_0RG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_0LF0LF_0RG0LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12791_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_0RG0LF_0LD0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE0LD_0LG1LB_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12791_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE1RB_1LC1LB_0RG0LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12791_06 : ~halts (TM_from_str "1RB---_1LC0RG_0LA1LD_1RD1LE_0LB0LF_1RE0LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RA1RD_1LD1RE_0RB0RF_1LE0RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_07 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_08 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LG_0LE0LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RG_0RE0RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12791_09 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1RD_0RB0LE_1LB0LC_1LA0RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RF1LD_0LB0RE_1RB0RC_1RA0LG_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_10 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_0LE0RF_1RF0LF_0RA1RB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_11 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1LE1RC_1RF0LD_0LD0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RE1RD_1LF0RC_0LD1RG_1RC0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12791_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RD1RE_1LE0RF_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12791_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1RE1RF_0RA0RD_0RB0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
