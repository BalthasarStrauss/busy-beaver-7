(* SBC7_14383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14383_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1RE1LF_0RF0RB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1LE1RF_0LF0LB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14383_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0LD_0RE0LG_0LB---_1RD1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14383_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0RD_0RC0LE_1LA---_1LD0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0LD_0LC0RE_1RA---_1RD0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_14383_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RG0LD_0LE0LD_1RF1RB_0RA---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA0RF_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA1RF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA1RG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_0LF0LG_0RA1RF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_0LF1LF_0RA1RF_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RA1LE_1RF0LB_0RE1LA_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14383_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RE1LF_1RB0RF_1LG0LB_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14383_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_1RG0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14383_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1LE1RA_1LF0RB_0LA0RE_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14383_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1LE1RA_1LF0RB_0LA1LD_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14383_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RD_0RE0LC_1LF1RA_0LA1RD_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
