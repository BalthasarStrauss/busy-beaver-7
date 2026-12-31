(* SBC7_12840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12840_00 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC0RF_1RF1LF_1RG0RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_01 : ~halts (TM_from_str "1RB---_1LC0RC_0LF0RD_0LF1LE_0RB0LD_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RF0LD_0RF1RE_0LB0RD_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12840_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF---_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF---_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12840_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF0LG_1RG1RD_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF0LD_1RD1RG_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0RE0LG_0LF0RA_1LG0RA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12840_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0RG_0LF0RA_1RE1LD_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1RG_0LF0RA_1LD1LD_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LC_1RF1LG_0LD0RA_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12840_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LG_1RF1RC_0LD0RA_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF0RG_0LD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LF_1RF0LD_0RE0RA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12840_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE1RB_1RG0LF_0LD1LE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12840_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_0LD0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
