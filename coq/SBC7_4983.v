(* SBC7_4983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_4983_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0RG_1LE0LA_1LF0LE_1LA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0LG_1RE0RA_1RF0RE_1RA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD1RG_0RE---_1LD1LF_0LG1LB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4983_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LB1RD_0LE---_1LG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4983_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LB1RD_0LE---_1RG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_4983_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0RG_0LE1LB_0LF1LC_1RA---_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE---_1RA0LF_1LD1LG_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_4983_06 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_07 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LG1LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_4983_08 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LG1LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RG0LF_0LB1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_10 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RG0LF_1LD1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_11 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RG0LF_1LD1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_4983_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RF_0LE1LB_0LF1LC_1RA0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4983_13 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RG_0RE---_1LD1LF_0LG1LB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4983_14 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LB_0LE---_1LG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
