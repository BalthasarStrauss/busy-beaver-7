(* SBC7_12966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RG0LB_0RE0RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RG0LF_0RG0RA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_02 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RG_0RF0LB_0LB0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RG_0RF0LB_0LB0RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RG_0RF0LB_1LD0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RG_0RF0LE_0LB0RA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12966_06 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_0RE1RB_0RF0LE_0LB0RA_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12966_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA0LE_0RG1LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12966_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RB_0RG0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12966_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RC_0RG0LF_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12966_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE1LG_0RB0LF_0LD0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1LE1RG_0LB0RF_0RD0LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12966_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE1LG_0RB0LF_0LD0RF_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1LE1RG_0LB0RF_0RD0LF_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=11100 d1=11110 d1a=- *)
Lemma sbc7_12966_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0RD_1LG1RC_0LG1LA_0RC1LB_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RE0LD_1RG1LC_0RG1RA_0LC1RB_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1;0;0] [0] [1;1;1;0;0] [1;1;1;1;0] [0;1;1;0;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12966_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_1LE0LE_1RF1RE_0LG1RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12966_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1LG_0LC1LG_1RE1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF1RD_1RE1RG_0RC1RG_1LE1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
