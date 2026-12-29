(* SBC7_8000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RF_1LB0LG_0LA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LF_1RB0RG_0RA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RF_1LB0RG_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LF_1RB0LG_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RF_1LB1LG_0LA1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LF_1RB1RG_0RA1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RG_1LB---_0LA0LF_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LG_1RB---_0RA0RF_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RG_1LB---_0LA1LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LG_1RB---_0RA1RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE0RG_1LB---_0LA1LB_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE0LG_1RB---_0RA1RB_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE1RB_1LB0RG_0LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE1LB_1RB0LG_0RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8000_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LF_1LE1RB_1LB0RG_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RF_1RE1LB_1RB0LG_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8000_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_0LF---_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_0RF---_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8000_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_0LF---_0LA1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_0RF---_0RA1RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8000_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_0LF---_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_0RF---_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8000_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_0LF---_0LA1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_0RF---_0RA1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8000_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_1LF---_0LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_1RF---_0RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_8000_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE1LA_0LF0RA_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE1RA_0RF0LA_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8000_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE1LA_0RF0RA_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE1RA_0LF0LA_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
