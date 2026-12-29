(* SBC7_4332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4332_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE1RF_0LA1LE_1LE0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE1LF_0RA1RE_1RE0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4332_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RA_0RF1LD_0LA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4332_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RG_1RG1RF_1LD0LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4332_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4332_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4332_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4332_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LG0RB_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_4332_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RF_1RG1LF_0LE0RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4332_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_4332_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0RE1RF_1RG1LF_0LE0RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4332_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LC_0LA1LE_0LG1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RC_0RA1RE_0RG1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4332_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LG_0LA1LE_0LG1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RG_0RA1RE_0RG1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4332_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LG_0LA1LE_1LF1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RG_0RA1RE_1RF1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4332_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LG_0LA1LE_1RE1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RG_0RA1RE_1LE1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4332_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1RE0RB_0LF1LF_0RD0LA_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
