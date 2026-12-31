(* SBC7_17142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17142_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_0LB1LD_1LE0RB_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17142_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_0LC1LD_1LE0RB_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17142_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_0RG1LD_1LE0RB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17142_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0LG_0RA---_0LG1RD_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0RG_0LA---_0RG1LD_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17142_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0LE0LB_1RA0LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17142_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_1LB0LG_0RA0LF_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE1RD_1RB0RG_0LA0RF_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17142_06 : ~halts (TM_from_str "1RB1RF_0LC1LC_0LC1LD_1LE0RB_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_07 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE---_1RC0LC_0RG0RD_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_08 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE---_1RC0LC_0RG1RC_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_09 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_10 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_11 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_12 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_13 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17142_14 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0RG_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
