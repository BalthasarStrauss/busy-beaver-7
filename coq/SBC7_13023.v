(* SBC7_13023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF0RA_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13023_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1LA_1LE1LA_1LF0LF_1LG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LD1RA_1RE1RA_1RF0RF_1RG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LF_0LD0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LF_0LD0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13023_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1RG_0LF0RA_1LD0RE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1RG_0LF0RA_1LD0RE_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1RG_0LF0RA_1RA1LD_0LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF1RG_0LE0RA_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13023_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LF_1RF1RG_0LD0RA_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RA_1RF1RG_0LD0RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13023_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RA_1RF1RG_0LD0RA_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE1RG_1RF1RB_0RA1LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13023_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1LA_1LD1LE_1LF0LG_0LB0LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD1RA_1RD1RE_1RF0RG_0RB0RE_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13023_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0RF_1RF0LF_0RA1RC_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
