(* SBC7_18920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18920_00 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LF1RD_0RB0LE_0RB0LC_1RE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RF1LD_0LB0RE_0LB0RC_1LE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18920_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1RD_1LE1LA_1LB0LD_---0RG_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18920_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1RD_1LE1LA_1LB0LD_---1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18920_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18920_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18920_05 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LB_0RE0RG_1RF0RC_0LB1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18920_06 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0LD_1RE0LF_0RB0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18920_07 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18920_08 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18920_09 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18920_10 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RF0LD_1RE0LF_0RB1RG_0RB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18920_11 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RF0LD_1RE0LF_0RB1RG_0RB0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18920_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF0LC_0LA1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18920_13 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF1LC_0LA1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18920_14 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF1RD_0LA1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
