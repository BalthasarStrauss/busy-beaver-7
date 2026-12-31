(* SBC7_19090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19090_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_1RE1RA_1LF---_0RA0LF_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19090_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LC1RA_1RF1LE_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19090_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LC1RA_1RF1RG_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19090_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LC1RB_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19090_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LC1LA_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19090_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LC1RB_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_19090_06 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD0RG_0LE0LF_0RA0RF_1LC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19090_07 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1RE1LG_1LE0LA_0LC---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19090_08 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0LE_0RC0RA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19090_09 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0LE_0RC0RA_1LF1LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19090_10 : ~halts (TM_from_str "1RB0RF_0RC0RC_0LD1LE_1RE0RB_0LF1RA_1LC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19090_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0RA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19090_12 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0RA_1LF1LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19090_13 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LG_1LE0RE_1LA1RF_0RD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RG_1RE0LE_1RA1LF_0LD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19090_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1RE_0LE---_1RB0LF_1LG0LB_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
