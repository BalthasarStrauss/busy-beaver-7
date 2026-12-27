(* BSIM7_5463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55935756213581 ops=34604682 p=10 *)
Lemma bsim_5463_00 : halts (TM_from_str "1RB1LD_1LC0LA_---0LD_1LE0RD_1RF0LF_1LG1RD_1LD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34604698). vm_cast_no_check (eq_refl (Some true)). Qed.
