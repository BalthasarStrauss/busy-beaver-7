(* SBC7_18585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18585_00 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RE_1RA1RG_1RF1LA_1RG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18585_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1LF_0LA0RG_1LA---_1RG1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18585_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1LF_1LA0RG_1LA---_1RG1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA---_0RF1LG_1LG1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_05 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA0LG_0RF1LD_1LD1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_06 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_07 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_08 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18585_09 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LE---_0RG1LF_0LA0RC_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18585_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF0LG_1LC1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18585_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF1LG_1LA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18585_12 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF1LG_1LA1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18585_13 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RD_1RE0LA_0RF1LG_1LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18585_14 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RD_1RE0LA_0RF1LG_1LG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
