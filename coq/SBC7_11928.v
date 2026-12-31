(* SBC7_11928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_00 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RB_1LB---_0RG0RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_01 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RB_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_02 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RB_1LB---_0RG0RE_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_03 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE1LF_1LB---_0RG0RE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE1LF_1LB---_0RG0RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11928_05 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE1LF_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=1 *)
Lemma sbc7_11928_06 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA1LD_0LE0RA_0LF1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11928_07 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RE1LD_1LB0RB_0LA0LG_0RD0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LF_1LE1RD_1RB0LB_0RA0RG_0LD0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11928_08 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LD0RC_1RE1LF_1LA---_0LE0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11928_09 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LD1LB_1LE0RC_1RA0LC_0RA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11928_10 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11928_11 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11928_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RF1LD_0LE0RB_1LB---_1RB0RE_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_11928_13 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LF1LD_1LE0LC_1RA0LD_0LD0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1RF1RD_1RE0RC_1LA0RD_0RD0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11928_14 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RE0LD_1LB0RA_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.
