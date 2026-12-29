(* SBC7_4522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4522_00 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB---_1LF1RE_0RD0LG_0LA0LF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB---_1RF1LE_0LD0RG_0RA0RF_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4522_01 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0LE_1LB0LD_0RF1RE_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4522_02 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0LE_1LB0LD_1RG1RF_0RE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4522_03 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1LF1RG_0RE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4522_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4522_05 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4522_06 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4522_07 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4522_08 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB1LF_0LA0LE_1LD---_1RB0RF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB1RF_0RA0RE_1RD---_1LB0LF_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4522_09 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB1LF_0LA0LE_1LD---_1RB0RF_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB1RF_0RA0RE_1RD---_1LB0LF_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4522_10 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB1LF_0LA0LE_1LD---_1RB0RF_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB1RF_0RA0RE_1RD---_1LB0LF_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4522_11 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0LE_1LB0LD_0RF1RE_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4522_12 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0LE_1LB0LD_1RG1RF_0RE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4522_13 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RE_1LB0LD_1LF1RG_0RE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4522_14 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
