(* SBC7_17087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17087_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17087_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0RD_1RF0LE_0RB0RG_0LA0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17087_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF0LD_0LE---_1LC0RG_1RF0RE_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17087_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF0LD_0LE0RB_1LC0RG_1RF0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17087_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF1RD_0RE0LD_1LF0RG_0RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17087_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF1RD_0RE0LD_1LF0RG_0RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17087_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RD0LD_0RE0LA_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17087_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RF0LD_0RE0LA_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17087_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RF0LD_1LE0RF_1LA0LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0LF0RD_1RE0LF_1RA0RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17087_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA1LA_0LF0RB_1RF0LD_1LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17087_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA1LB_0LF0RB_1RF0LD_1LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17087_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LF0LD_0LE0RB_1LC0RG_1RB1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17087_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RA0LD_0RC0LF_1RA1RC_1LB1LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17087_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RA0LD_0RE0LF_1RA1RC_1LB1LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17087_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RA0LD_1LC0LB_1RF---_1RG0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
