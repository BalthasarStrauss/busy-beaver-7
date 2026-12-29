(* BSIM7_12906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65977421090075 ops=38575822 p=7 *)
Lemma bsim_12906_00 : halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1LB1RF_1LA0RA_1LG0LE_---0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 38575838). vm_cast_no_check (eq_refl (Some true)). Qed.
