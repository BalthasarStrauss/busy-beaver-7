(* SBC7_8174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8174_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_0LA1RG_1LD0RF_---0RB_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8174_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_0LA1RG_1LG0RF_---0RB_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8174_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_0LA1RG_1RA0RF_---0RB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8174_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_0LA1RG_1RA0RF_---0RB_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8174_04 : ~halts (TM_from_str "1RB1LD_0RC1LF_0LD1RE_0LA1RE_1RF0RG_1LD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8174_05 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD---_1LE1RB_0LF0LA_1RG0RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD---_1RE1LB_0RF0RA_1LG0LF_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8174_06 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LB_1LE1RB_0RB---_0LG0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RB_1RE1LB_0LB---_0RG0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8174_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LB_1LE1RB_0RB---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RB_1RE1LB_0LB---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8174_08 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LE_1LE1RB_0LF---_0LA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RE_1RE1LB_0RF---_0RA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8174_09 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LE_1LE1RB_0LF---_0LA0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RE_1RE1LB_0RF---_0RA0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8174_10 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LE_1LE1RB_0LF---_0LA0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RE_1RE1LB_0RF---_0RA0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8174_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LF_1LE1RB_0RB---_0LG0LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RF_1RE1LB_0LB---_0RG0RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8174_12 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LF_1LE1RB_0RB---_0LG0LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RF_1RE1LB_0LB---_0RG0RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8174_13 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LF_1LE1RB_0RB---_0LG0RD_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RF_1RE1LB_0LB---_0RG0LD_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8174_14 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0LF_1LE1RB_0RB---_0LG0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0RF_1RE1LB_0LB---_0RG0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
