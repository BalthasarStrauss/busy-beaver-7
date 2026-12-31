(* SBC7_8318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8318_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RF_1RF1RE_1LA0LE_1RG0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8318_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RF1LE_0RB---_1LA0LF_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8318_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RF1LE_0RB---_1LA0LF_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8318_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RF1LE_0RB---_1LA0LF_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8318_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LB_0LG0RE_1RB0LF_0LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RB_0RG0LE_1LB0RF_0RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8318_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LB_0LG0RE_1RB0LF_0LC---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RB_0RG0LE_1LB0RF_0RC---_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8318_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LE_0LF0RC_0LC---_0LG0RA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RE_0RF0LC_0RC---_0RG0LA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8318_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LE_0LF0RC_0LC---_0LG0RG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RE_0RF0LC_0RC---_0RG0LG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8318_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LD_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RD_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8318_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LD_---0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RD_---0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8318_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LE_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RE_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8318_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LE_---0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RE_---0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8318_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LG_0LG0RE_1RB0LF_0LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RG_0RG0LE_1LB0RF_0RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8318_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LG_1RF0LE_1LC0LD_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RG_1LF0RE_1RC0RD_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8318_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LG_1RF0LE_1LC0LE_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RG_1LF0RE_1RC0RE_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.
