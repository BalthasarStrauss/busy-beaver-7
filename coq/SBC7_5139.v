(* SBC7_5139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5139_00 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_0LE1LE_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_0RE1RE_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_01 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_0LE1LG_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_0RE1RG_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_02 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_0LE1RG_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_0RE1LG_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5139_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_0LA0LE_1LF0RA_1LG0LF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1LD_0RA0RE_1RF0LA_1RG0RF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5139_04 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_0RC0RA_0LE0LF_1RG1LF_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_05 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE0RB_1RA0LD_1LC0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5139_06 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE0RB_1RA0LD_1LE0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5139_07 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE0RB_1RA1RC_1LC0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_08 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_0LD0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_09 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1LC0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_10 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1LE0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_11 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_12 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5139_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RF_1RA0LD_1LC0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
