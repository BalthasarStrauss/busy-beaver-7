(* SBC7_15720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15720_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RE_1RF0RA_1LD0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15720_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RG_1RF---_1LD0RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE---_0RF1LF_0LA0RB_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE---_0RF1LF_0LA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE0RB_0RF1RF_0LA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1LE_0RF1RF_0LA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1RB_0RF1RF_0LA0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15720_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1RB_0RF1RF_0LA0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1RB_0RF1RF_0LA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15720_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RG_0LE---_1RB1LF_0RA0RB_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15720_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RG_0RE0RB_1RB1LF_0LA---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0LE_0LA1RE_0RF0LA_1RA---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15720_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0RF_1LE0RA_0LB1LF_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0LF_1RE0LA_0RB1RF_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RE_0LA0LB_0RF0LA_1RA0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15720_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RE_0LA1LB_0RF0LB_1RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
