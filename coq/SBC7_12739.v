(* SBC7_12739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12739_00 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC0RB_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12739_01 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC1LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_12739_02 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RA_1LF1LB_0RG1LD_0LB0RF_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0RD0LA_1RF1RB_0LG1RD_0RB0LF_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12739_03 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0LF1RE_1LF0RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12739_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RD_1RE0LF_1LD0RA_0RG1RC_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12739_05 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RF_1RE0LF_1LD0RA_0RG1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12739_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1LF1LE_0LF0LD_0RG1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1RF1RE_0RF0RD_0LG1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12739_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RG1LE_0RF1RB_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12739_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LE0LD_1RF1LB_0RB0LB_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12739_09 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_1RD0RA_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_1LD0LA_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12739_10 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_0LE1RD_1LF0LF_1LB0LF_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12739_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LB0LE_1LF1LE_0LC1LA_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RB0RE_1RF1RE_0RC1RA_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12739_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF0LE_0LF0LC_1LB0RA_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_12739_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF1LC_0RB0LF_1RE1LA_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RF1RC_0LB0RF_1LE1RA_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C D [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12739_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
