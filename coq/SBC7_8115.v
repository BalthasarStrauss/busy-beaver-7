(* SBC7_8115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8115_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LD_1LE1RB_0LF0RE_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RD_1RE1LB_0RF0LE_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF---_0LA0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF---_0RA0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF---_0LA1LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF---_0RA1RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0LB_0LA1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0RB_0RA1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RD_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LD_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8115_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RD_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LD_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RD_0LA1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LD_0RA1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RE_0LA0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LE_0RA0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8115_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0RE_0LA1LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0LE_0RA1RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8115_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LG_1LE1RB_0LF0LB_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RG_1RE1LB_0RF0RB_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8115_11 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LG_1LE1RB_0LF0RD_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RG_1RE1LB_0RF0LD_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8115_12 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RB_1LE0RG_0LF---_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LB_1RE0LG_0RF---_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8115_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RB_1LE0RG_0LF---_0LA0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LB_1RE0LG_0RF---_0RA0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8115_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RB_1LE0RG_0LF---_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LB_1RE0LG_0RF---_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
