(* SBC7_3288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3288_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LA1RF_1LF1RF_0RB0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3288_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1LC_0LA1RG_1RF1RF_1LB0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3288_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RB_0LA1RG_1RF0LG_1LB0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3288_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RB_0LA1RG_1RF1RF_1LB0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3288_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA0LF_1LD0RA_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LG_1RA0RF_1RD0LA_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3288_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA0LF_1LD0RA_0LA0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LG_1RA0RF_1RD0LA_0RA0LF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3288_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA0LF_1LD1LB_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LG_1RA0RF_1RD1RB_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3288_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA0LF_1LD1RG_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LG_1RA0RF_1RD1LG_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3288_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA1RF_1LF0RD_0RB0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3288_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RG_1LA1RF_1LF0RD_0RB0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
