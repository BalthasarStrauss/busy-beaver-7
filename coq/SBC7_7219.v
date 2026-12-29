(* SBC7_7219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_00 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RA_1LD0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LA_1RD0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_01 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RA_1LD0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LA_1RD0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_02 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LB0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RB0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_03 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LB0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RB0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LC0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RC0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_05 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LC0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RC0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LE0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RE0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_08 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LE0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RE0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7219_09 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7219_10 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LF0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RF0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_11 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LC_1LC0RA_0LG---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RC_1RC0LA_0RG---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7219_12 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LC_1LC0RA_0LG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RC_1RC0LA_0RG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7219_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LC_1LD0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RC_1RD0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7219_14 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LE_1LC0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RE_1RC0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
