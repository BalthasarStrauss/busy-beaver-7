(* SBC7_12963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF1RG_1RD0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LE_1RF0LD_0LG0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LG_1RF1RC_0LD0RA_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RG_1RF0RG_0LD0RA_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF0LD_0LD0RA_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12963_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE---_1RF0LF_0RA1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE---_1RG0LF_1LE1RD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12963_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE0LE_0RA0LF_0RA0LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12963_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_1RB0LD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12963_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_1RF0LF_0LG0LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12963_12 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_0RA1RE_1RC1LF_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_0LA1LE_1LC1RF_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12963_13 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_0RA1RE_1RC1LF_1LG0LE_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_0LA1LE_1LC1RF_1RG0RE_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12963_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1LF1RA_0LG1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
