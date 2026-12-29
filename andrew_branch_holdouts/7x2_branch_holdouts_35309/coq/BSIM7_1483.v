(* BSIM7_1483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1015652974703 ops=2717479 p=10 *)
Lemma bsim_1483_00 : halts (TM_from_str "1RB1RC_1LC1LE_0RF1LD_1RA0LD_1RG0RA_1RD0RE_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 2717495). vm_cast_no_check (eq_refl (Some true)). Qed.
