(* BSIM7_8314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464828299217 ops=39082178 p=12 *)
Lemma bsim_8314_00 : halts (TM_from_str "1RB0RF_0RC1RF_1RD1RA_1LE0LD_1LB0LD_1RA1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39082194). vm_cast_no_check (eq_refl (Some true)). Qed.
