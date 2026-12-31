(* SBC7_20305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20305_00 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RE1LD_1RA0LC_1LF---_1RG0LG_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_20305_01 : ~halts (TM_from_str "1RB1RF_1LC---_0LF0LD_1RE1LC_0RC0LE_1RG0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20305_02 : ~halts (TM_from_str "1RB1RF_1LC---_0RA0LD_1RE1LG_1RF0RB_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20305_03 : ~halts (TM_from_str "1RB1RF_1LC---_0RA0LD_1RE1LG_1RF0RB_1LC0RD_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20305_04 : ~halts (TM_from_str "1RB1RF_1LC---_0RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_20305_05 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1RE1LB_0RA0LG_1RC0RD_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_1LE1RB_0LA0RG_1LC0LD_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20305_06 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0RD_---1RC_0LA1RE_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RE0LD_---1LC_0RA1LE_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20305_07 : ~halts (TM_from_str "1RB1RF_1LC---_1LG1LD_1LE1LF_0LF1RA_1RC0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RG1RD_1RE1RF_0RF1LA_1LC0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20305_08 : ~halts (TM_from_str "1RB1RF_1LC---_1LG1RD_1LG1RE_1RF0RA_0RG0RE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20305_09 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_0RB1LC_1RA1LE_1RC0RG_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20305_10 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_1LC1RB_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20305_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_1LC1RD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20305_12 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1RD_1LE0LE_1LF1LD_1LG0RA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LE1LD_1RE0RE_1RF1RD_1RG0LA_0RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20305_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0RC_0RE1LG_1LA---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0LC_0LE1RG_1RA---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20305_14 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RE1LD_0LC1LG_1RB0LC_1RC---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_0LE1RD_0RC1RG_1LB0RC_1LC---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
