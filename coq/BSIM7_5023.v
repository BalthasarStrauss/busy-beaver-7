(* BSIM7_5023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45047312646478 ops=28084756 p=12 *)
Lemma bsim_5023_00 : halts (TM_from_str "1RB1LF_1LC1RA_0LE0LD_1LC1RD_1LA1LG_1RF0RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28084772). vm_cast_no_check (eq_refl (Some true)). Qed.
