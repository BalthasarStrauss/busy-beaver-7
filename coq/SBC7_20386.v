(* SBC7_20386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20386_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RG0LD_1LE0RG_1LF---_1RA1LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20386_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RB_1RG0RF_0RB---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20386_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RE_1RG0RF_0RB---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20386_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LC_1RB1RE_1RG1RF_1LC0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RC_1LB1LE_1LG1LF_1RC0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20386_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20386_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20386_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20386_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20386_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20386_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20386_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20386_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20386_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20386_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20386_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
