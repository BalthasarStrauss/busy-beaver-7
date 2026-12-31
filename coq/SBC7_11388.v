(* SBC7_11388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11388_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_0LE1LC_1RF1RA_1RD---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11388_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11388_02 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE1LD_0LB0RC_0RF0RF_0RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11388_03 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE1LD_0LB0RC_0RF0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11388_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF0RA_1LE1LC_1LF0LD_0LC1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11388_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF0RA_1LE1LC_1LF0LD_0LC1RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11388_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_0LE0RC_1LC0LE_1RA0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11388_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RG0RA_1LE---_1LG0LF_1LE1LC_0LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11388_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RD_1LE1RG_1LF0LE_1RC0LD_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0LC_1LB1RG_1LE0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0LC_1LB1RG_1LG0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0LC_1LB1RG_1RE0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0LC_1LB1RG_1RG0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0RB_1LB1RG_1LE0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11388_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_0RE0RB_1LB1RG_1LG0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.
