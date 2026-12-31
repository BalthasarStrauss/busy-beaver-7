(* SBC7_20314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20314_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_1LF0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20314_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0RF_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20314_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0RG_1LE---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20314_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RE0LD_1LE1LC_1RA0LG_1RB---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20314_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RE0LD_1LE1LC_1RA0LG_1RB---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20314_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RG0LD_1LA0LB_1RA0RF_0LE0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_20314_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LA---_1LC0RA_0LF1LG_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA0RD_1RA---_1RC0LA_0RF1RG_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_20314_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1RE1LG_1RA0LB_0RC---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20314_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LD_1RE0LB_1RA1RG_1LC0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LD1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_1LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_1LC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_20314_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_1LC1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
