(* SBC7_20115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20115_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE1LG_1RB0LB_1RE1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20115_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE1RG_1RB0LB_1RE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20115_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RB1LD_0RD0LE_1LA1LD_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20115_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RB1LD_0RD0LE_1LA1LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF0RE_0RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF1LC_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF1LC_0RC0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF1LC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC1LE_1LC0RC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20115_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC1LE_1LC0RC_0RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20115_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RG0LD_1RE0LE_0RF1RA_1LB0RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20115_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LE1RD_1LE1LA_0LG0LF_0LD0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RE1LD_1RE1RA_0RG0RF_0RD0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20115_12 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RB0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20115_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RE0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20115_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RG0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
