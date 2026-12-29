(* SBC7_659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_659_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RE1LC_0RC1RA_1RG0RF_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_659_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RE1LC_0RC1RA_1RG0RF_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_659_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_0RB0LC_0LF0RC_1RD1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RF1RD_0LB0RC_0RF0LC_1LD1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_659_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1RD_0LE1LD_1LA1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0010 d1a=1 *)
Lemma sbc7_659_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA0RF_1RF0LB_0RB1RA_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0010 d1a=1 *)
Lemma sbc7_659_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA0RF_1RF0LB_0RB1RA_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0010 d1a=1 *)
Lemma sbc7_659_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA0RF_1RF1RC_0RB1RA_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_659_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1LE_1RF0LB_0RB0RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_659_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1LG_0RF0LB_0RB1RF_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_659_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1LG_0RF0RC_0RB1RF_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_659_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1LG_1RF0LB_0RB0RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_659_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1LG_1RF1RC_0RB0RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_659_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1RF_0RF0LB_0RB1RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_659_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LA1RF_0RF0RC_0RB1RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_659_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA1LE_1RF0LB_0RB0RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
