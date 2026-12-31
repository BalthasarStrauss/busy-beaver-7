(* SBC7_17321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17321_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17321_01 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17321_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF0LD_1RA0LE_0RE1LC_1LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17321_03 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD0LB_1LC0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17321_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LB0LD_1LE0LA_0RF0RC_0LB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17321_05 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0RD_---1RC_1RG0LF_0RB0LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17321_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0RD_0RG0LB_1RF1RB_0LA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17321_07 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE1LD_1LA0RE_1LF0LB_---0RA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17321_08 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LF0LD_1LE0LA_0RF0RC_0LB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17321_09 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LG0LD_0RA---_0LF0RD_1RD0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17321_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LA0LD_0RB0LG_0RF0RB_1RA---_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17321_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RB0RF_1LB0LD_1RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1LB0LF_1RB0RD_1LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_17321_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LD_1RA0LE_1LF0RD_1RB1LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17321_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RC0LD_1LE1RE_0RF0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17321_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_1RE0RD_1RF0RB_0RA1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
