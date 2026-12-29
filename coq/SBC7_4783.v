(* SBC7_4783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4783_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LG_1RF0LD_0RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RG_1LF0RD_0LA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4783_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB1LG_1RF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB1RG_1LF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4783_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB1LG_1RF0LD_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB1RG_1LF0RD_0LA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4783_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB1RB_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB1LB_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4783_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RD0LE_1LB0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4783_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RD0LE_1LB0RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4783_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RD0LE_1LF0RG_1LC---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4783_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RD0LE_1LF0RG_1LC---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4783_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RB0LD_1LE1LE_1LF0RA_1LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LB0RD_1RE1RE_1RF0LA_1RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4783_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RB0LD_1LE1LE_1LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LB0RD_1RE1RE_1RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4783_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RB0LD_1RA0RG_1LF1RD_1LC1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4783_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_0LC1RB_1LF0RG_1RA0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4783_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_1LC1LF_0LF1RA_0RC1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4783_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RF1LD_0RE1RB_0RF0LE_0LB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4783_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE0LB_1RA0LD_0RG1RA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
